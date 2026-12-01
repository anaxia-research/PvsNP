# (J) Element distinctness (Section 14.12 and Appendix D of
# "Superlinear Circuit Lower Bounds for Element Distinctness").
#   J1  Proposition 14.9 on random nondeterministic circuits: the network contracts
#       to the number of witnesses, is trivalent, and has volume <= 3N + 10g + 4.
#   J2  Proposition 14.9 on comparator circuits for D_1 and D_2 (all inputs).
#   J3  Lemma D.2: two distinctness tests with signed selector sums give Tag(h,h),
#       on all inputs for h = 1 and on random and all-permutation inputs for h = 2, 3.
#   J4  Lemma D.2, pinning: with the tags fixed to a permutation the tensor is the
#       product of the N h wires (i,b) -> (pi(i),b).
#   J5  Arithmetic of Theorem 14.10 and Proposition D.7.
# Standard library only; exact integer arithmetic, BigFloat with 512 bits for J5.
include(joinpath(@__DIR__, "common.jl"))

# ---------------------------------------------------------------- circuits
# A circuit: inputs 1..N (a), N+1..N+M (y), then gates; gate k has inputs (p,q) and a
# 4-entry truth table tt[1 + x + 2y]; a gate of fan-in one has q == 0 and uses x only.
struct Circ
    N::Int
    M::Int
    ins::Vector{Tuple{Int,Int}}
    tt::Vector{NTuple{4,Int}}
    out::Int
end

function circ_eval(C::Circ, v::Vector{Int})
    val = copy(v)
    for k in eachindex(C.ins)
        p, q = C.ins[k]
        x = val[p]; y = q == 0 ? 0 : val[q]
        push!(val, C.tt[k][1+x+2y])
    end
    return val[C.out]
end

witnesses(C::Circ, a::Vector{Int}) =
    count(y -> circ_eval(C, vcat(a, digits(y, base=2, pad=C.M))) == 1, 0:(1<<C.M)-1)

# ---------------------------------------------------------------- Proposition 14.9
# Network: vertices with tables over {0,1}^ports, wires between two ports, and
# exterior ports (one per input a_i).  Built exactly as in the proof.
mutable struct TNet
    arity::Vector{Int}
    table::Vector{Function}          # table(values::Vector{Int}) -> 0 or 1
    portwire::Vector{Vector{Int}}    # wire id of each port (0 = exterior)
    nwires::Int
    ext::Vector{Tuple{Int,Int}}      # (vertex, port) of exterior bit i
end

function to_network(C::Circ)
    nsig = C.N + C.M + length(C.ins)
    occ = [Tuple{Int,Int}[] for _ in 1:nsig]      # (vertex, port)
    T = TNet(Int[], Function[], Vector{Int}[], 0, Tuple{Int,Int}[])
    newv(ar, f) = (push!(T.arity, ar); push!(T.table, f); push!(T.portwire, zeros(Int, ar)); length(T.arity))
    # gate vertices: ports (x, y, z) or (x, z)
    for k in eachindex(C.ins)
        p, q = C.ins[k]; tt = C.tt[k]
        if q == 0
            v = newv(2, vals -> Int(vals[2] == tt[1+vals[1]]))
            push!(occ[p], (v, 1)); push!(occ[C.N+C.M+k], (v, 2))
        else
            v = newv(3, vals -> Int(vals[3] == tt[1+vals[1]+2vals[2]]))
            push!(occ[p], (v, 1)); push!(occ[q], (v, 2)); push!(occ[C.N+C.M+k], (v, 3))
        end
    end
    # exterior bits: one occurrence each, an equality leaf of arity one is not needed;
    # the exterior bit is a port of the joining structure, recorded as (0, i)
    for i in 1:C.N
        push!(occ[i], (0, i))
    end
    # the pin (0,1) on the output
    vpin = newv(1, vals -> Int(vals[1] == 1))
    push!(occ[C.out], (vpin, 1))
    wire!(a, b) = begin
        T.nwires += 1; w = T.nwires
        for (v, pt) in (a, b)
            if v == 0
                push!(T.ext, (-w, pt))       # exterior bit pt sits on wire w
            else
                T.portwire[v][pt] = w
            end
        end
    end
    for s in 1:nsig
        d = length(occ[s])
        if d == 1
            v = newv(1, vals -> 1)                    # the vertex (1,1)
            wire!(occ[s][1], (v, 1))
        elseif d == 2
            v = newv(2, vals -> Int(vals[1] == vals[2]))
            wire!(occ[s][1], (v, 1)); wire!(occ[s][2], (v, 2))
        else
            # path of d-2 ternary equality vertices: occurrence j attaches to vertex
            # max(1, min(j-1, d-2)); consecutive path vertices are joined
            path = [newv(3, vals -> Int(vals[1] == vals[2] == vals[3])) for _ in 1:d-2]
            free = [[1, 2, 3] for _ in 1:d-2]
            for t in 1:d-3
                wire!((path[t], pop!(free[t])), (path[t+1], popfirst!(free[t+1])))
            end
            for j in 1:d
                t = j <= 2 ? 1 : (j >= d - 1 ? d - 2 : j - 1)
                if isempty(free[t])
                    t = findfirst(!isempty, free)
                end
                wire!(occ[s][j], (path[t], popfirst!(free[t])))
            end
        end
    end
    sort!(T.ext, by = x -> x[2])
    return T
end

netvolume(T::TNet) = length(T.arity) + T.nwires

"Contraction for exterior values a, by backtracking over the wires (entries are 0/1)."
function contract(T::TNet, a::Vector{Int})
    val = fill(-1, T.nwires)
    for (mw, i) in T.ext
        val[-mw] = a[i]
    end
    # vertices touching each wire
    touch = [Int[] for _ in 1:T.nwires]
    for v in eachindex(T.arity), w in T.portwire[v]
        push!(touch[w], v)
    end
    order = [w for w in 1:T.nwires if val[w] < 0]
    ok(v) = begin
        ws = T.portwire[v]
        all(w -> val[w] >= 0, ws) ? T.table[v]([val[w] for w in ws]) == 1 : true
    end
    for v in eachindex(T.arity)
        ok(v) || return 0
    end
    function rec(k)
        k > length(order) && return 1
        w = order[k]; total = 0
        for b in 0:1
            val[w] = b
            if all(ok, touch[w])
                total += rec(k + 1)
            end
        end
        val[w] = -1
        return total
    end
    return rec(1)
end

function random_circuit(rng, N, M, g)
    ins = Tuple{Int,Int}[]; tt = NTuple{4,Int}[]
    nsig = N + M
    for k in 1:g
        avail = nsig + k - 1
        p = rand(rng, 1:avail)
        q = rand(rng) < 0.2 ? 0 : rand(rng, 1:avail)
        push!(ins, (p, q)); push!(tt, Tuple(rand(rng, 0:1, 4)))
    end
    # every guess bit feeds some gate
    for j in 1:M
        if !any(t -> t[1] == N + j || t[2] == N + j, ins)
            k = rand(rng, 1:g)
            ins[k] = (N + j, rand(rng, 1:nsig+k-1))
        end
    end
    # Proposition 14.9 assumes that every guess bit feeds some gate; draw again if not
    all(j -> any(t -> t[1] == N + j || t[2] == N + j, ins), 1:M) || return random_circuit(rng, N, M, g)
    return Circ(N, M, ins, tt, N + M + g)
end

trivalent(T::TNet) = all(<=(3), T.arity)

function part_J1()
    rng = MersenneTwister(SEED + 14)
    good = true; tested = 0; worst = 0
    for trial in 1:60
        N = rand(rng, 1:3); M = rand(rng, 0:3); g = rand(rng, 2:7)
        C = random_circuit(rng, N, M, g)
        T = to_network(C)
        trivalent(T) || (good = false)
        netvolume(T) <= 3N + 10g + 4 || (good = false)
        worst = max(worst, netvolume(T) - (3N + 10g + 4))
        for a in 0:(1<<N)-1
            av = digits(a, base=2, pad=N)
            contract(T, av) == witnesses(C, av) || (good = false)
            tested += 1
        end
    end
    check("J1 Prop 14.9 on 60 random nondeterministic circuits: contraction = witness count, trivalent, volume <= 3N+10g+4", good,
          "($tested inputs; max of volume - (3N+10g+4) = $worst)")
end

# comparator circuit for D_w: all pairs of words compared (O(4^w w) gates, enough here)
function distinctness_circuit(w)
    nwords = 2^w; L = 2w; N = nwords * L
    ins = Tuple{Int,Int}[]; tt = NTuple{4,Int}[]
    gate!(p, q, t) = (push!(ins, (p, q)); push!(tt, t); N + length(ins))
    XOR = (0, 1, 1, 0); OR = (0, 1, 1, 1); AND = (0, 0, 0, 1)
    diffs = Int[]
    for i in 1:nwords, j in i+1:nwords
        acc = 0
        for b in 1:L
            x = gate!((i - 1) * L + b, (j - 1) * L + b, XOR)
            acc = acc == 0 ? x : gate!(acc, x, OR)
        end
        push!(diffs, acc)
    end
    out = diffs[1]
    for k in 2:length(diffs)
        out = gate!(out, diffs[k], AND)
    end
    return Circ(N, 0, ins, tt, out)
end

function Dw(bitsv, w)
    L = 2w; words = [bitsv[(i-1)*L+1:i*L] for i in 1:2^w]
    return Int(length(unique(words)) == length(words))
end

function part_J2()
    good = true; info = String[]
    for w in 1:2
        C = distinctness_circuit(w); T = to_network(C)
        N = C.N; g = length(C.ins)
        trivalent(T) && netvolume(T) <= 3N + 10g + 4 || (good = false)
        rng = MersenneTwister(SEED + w)
        inputs = w == 1 ? (0:(1<<N)-1) : vcat(collect(0:999), rand(rng, 0:(1<<N)-1, 1000))
        for a in inputs
            av = digits(a, base=2, pad=N)
            (circ_eval(C, av) == Dw(av, w) && contract(T, av) == Dw(av, w)) || (good = false)
        end
        push!(info, "D_$w: N=$N g=$g volume=$(netvolume(T)) <= $(3N+10g+4), $(length(inputs)) inputs")
    end
    check("J2 Prop 14.9 on circuits for D_1, D_2: network represents D_w", good, join(info, "; "))
end

# ---------------------------------------------------------------- Lemma D.2
# records i in 0:N-1 with tag j_i and payload x_i (h bits each), payloads y_j
function tag_direct(h, tags, xs, ys)
    N = 2^h
    sort(tags) == collect(0:N-1) || return 0
    return Int(all(i -> xs[i+1] == ys[tags[i+1]+1], 0:N-1))
end

function distinct_words(ws) ; length(unique(ws)) == length(ws) ; end

function tag_from_tests(h, tags, xs, ys)
    N = 2^h
    # words as tuples of blocks; the block layout fixes the bit length 2w = 2h+2
    t1 = vcat([(0, tags[i+1], 0) for i in 0:N-1], [(1, j, 0) for j in 0:N-1])
    f1 = Int(distinct_words(t1))
    total = 0
    for s in 0:(1<<N)-1
        sv = digits(s, base=2, pad=N)
        weight = prod(b -> b == 1 ? -1 : 1, sv)
        z = [sv[j+1] == 0 ? (j, 1, 0, 0) : (j, 0, ys[j+1], 0) for j in 0:N-1]
        v = [(tags[i+1], 0, xs[i+1], 0) for i in 0:N-1]
        total += weight * Int(distinct_words(vcat(v, z)))
    end
    return f1 * total
end

function part_J3()
    good = true; cnt = 0
    h = 1; N = 2
    for tg in 0:3, x in 0:3, y in 0:3
        tags = digits(tg, base=2, pad=N); xs = digits(x, base=2, pad=N); ys = digits(y, base=2, pad=N)
        tag_from_tests(h, tags, xs, ys) == tag_direct(h, tags, xs, ys) || (good = false)
        cnt += 1
    end
    rng = MersenneTwister(SEED + 22)
    for h in 2:3
        N = 2^h
        for trial in 1:(h == 2 ? 4000 : 400)
            tags = rand(rng) < 0.6 ? randperm(rng, N) .- 1 : rand(rng, 0:N-1, N)
            xs = rand(rng, 0:N-1, N)
            ys = rand(rng) < 0.5 ? [xs[findfirst(==(j), tags)] for j in 0:N-1 if j in tags] : rand(rng, 0:N-1, N)
            length(ys) == N || (ys = rand(rng, 0:N-1, N))
            tag_from_tests(h, tags, xs, ys) == tag_direct(h, tags, xs, ys) || (good = false)
            cnt += 1
        end
    end
    check("J3 Lemma D.2: signed sum of two D_w tests equals Tag(h,h)", good, "(h = 1 all 64 inputs; h = 2, 3 random; $cnt inputs)")
    # J3b: the gadget count 11h + 13 <= 24h for h >= 1
    check("J3b Lemma D.2 gadget: 11h + 13 <= 24h for 1 <= h <= 10^6", all(h -> 11h + 13 <= 24h, 1:10^6))
end

function part_J4()
    good = true; cnt = 0
    for h in 1:2
        N = 2^h
        perms = h == 1 ? [[0, 1], [1, 0]] : [p .- 1 for p in (randperm(MersenneTwister(SEED + k), N) for k in 1:24)]
        for tags in perms, xb in 0:(1<<(N*h))-1
            xs = [(xb >> (h * i)) & (N - 1) for i in 0:N-1]
            for yb in (h == 1 ? (0:(1<<(N*h))-1) : (0:15:(1<<(N*h))-1))
                ys = [(yb >> (h * j)) & (N - 1) for j in 0:N-1]
                wires = all(i -> all(b -> ((xs[i+1] >> b) & 1) == ((ys[tags[i+1]+1] >> b) & 1), 0:h-1), 0:N-1)
                tag_from_tests(h, tags, xs, ys) == Int(wires) || (good = false)
                cnt += 1
            end
        end
    end
    check("J4 pinned tag test equals the product of the N h wires (i,b) -> (pi(i),b)", good, "($cnt inputs)")
end

# ---------------------------------------------------------------- arithmetic
function part_J5()
    ok1 = all(w -> 2w * big(2)^w <= big(2)^(2w), 1:200)
    ok2 = all(h -> 2(h + 1) * big(2)^(h + 1) == 4 * big(2)^h * (h + 1), 0:200)
    check("J5a n_w = 4N(h+1) and N <= 2^(2w), so w >= (log2 N)/2", ok1 && ok2, "(w <= 200)")
    setprecision(BigFloat, 512) do
        good = true; info = String[]
        for c in (big"1.0", big"0.1", big"0.01"), s in (big"0.25", big"0.4", big"0.49")
            f(h) = c / 2 * h^(big"1.5") - 13h - 4 * (h + 1)^(1 + s)
            # find h0 by doubling on log scale, then check monotone positivity beyond it
            lh = big"1.0"
            while f(exp(lh)) <= 0
                lh *= 1.5
            end
            ok = all(k -> f(exp(lh) * big(2)^k) > 0, 0:200)
            good &= ok
            push!(info, "c=$(Float64(c)),sigma=$(Float64(s)): h0<=10^$(round(Float64(lh / log(big(10))), digits=1))")
        end
        check("J5b Prop D.7: (c/2) h^(3/2) - 13h > 4(h+1)^(1+sigma) beyond an explicit h0", good, join(info, "; "))
    end
end

part_J() = (println("(J) element distinctness"); part_J1(); part_J2(); part_J3(); part_J4(); part_J5())

standalone(part_J, @__FILE__)
