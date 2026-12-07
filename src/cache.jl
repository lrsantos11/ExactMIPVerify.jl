const MIPLIB_INSTANCE_URL_BASE = "https://miplib.zib.de/WebData/instances"
const MIPLIB_SOLUTION_URL_BASE = "https://miplib.zib.de/downloads/solutions"

"""
    miplib_cache_dir() -> String

Return the local `Scratch.jl` cache directory for downloaded MIPLIB 2017 `.mps.gz` and `.sol.gz`
files (stored outside Git and Google Drive).
"""
miplib_cache_dir() = @get_scratch!("miplib2017")

function _normalize_instance_stem(name::AbstractString)
  s = strip(name)
  endswith(s, ".mps.gz") && return s[1:(end - 7)]
  endswith(s, ".mps") && return s[1:(end - 4)]
  endswith(s, ".sol.gz") && return s[1:(end - 7)]
  endswith(s, ".sol") && return s[1:(end - 4)]
  return String(s)
end

function _verify_gzip_header(path::AbstractString, url::AbstractString)
  ok = filesize(path) >= 2 && open(path, "r") do io
    b1 = read(io, UInt8)
    b2 = read(io, UInt8)
    b1 == 0x1f && b2 == 0x8b
  end
  if !ok
    rm(path; force = true)
    throw(
      ArgumentError(
        "No valid gzip archive at $url (server returned non-gzip/HTML redirect; solution or instance may be unarchived on MIPLIB).",
      ),
    )
  end
  return nothing
end

"""
    fetch_miplib_mps(name::AbstractString; force::Bool = false) -> String

Resolve the path to `<name>.mps.gz` (or `<name>.mps`), checking `ENV["MIPLIB_DIR"]` first and
otherwise downloading on demand into `miplib_cache_dir()` via `Scratch.jl`.
"""
function fetch_miplib_mps(name::AbstractString; force::Bool = false)
  stem = _normalize_instance_stem(name)
  if haskey(ENV, "MIPLIB_DIR") && !isempty(ENV["MIPLIB_DIR"])
    mirror = ENV["MIPLIB_DIR"]
    for cand in (joinpath(mirror, "$stem.mps.gz"), joinpath(mirror, "$stem.mps"))
      isfile(cand) && return cand
    end
  end

  dest = joinpath(miplib_cache_dir(), "$stem.mps.gz")
  if force || !isfile(dest) || filesize(dest) == 0
    url = "$MIPLIB_INSTANCE_URL_BASE/$stem.mps.gz"
    tmp = dest * ".part"
    Downloads.download(url, tmp)
    _verify_gzip_header(tmp, url)
    mv(tmp, dest; force = true)
  end
  return dest
end

"""
    fetch_miplib_sol(name::AbstractString; sol_index::Int = 1, force::Bool = false) -> String

Download on demand the reference MIPLIB 2017 `.sol.gz` solution file for `name` into
`miplib_cache_dir()` (checking `ENV["MIPLIB_DIR"]` first when `sol_index == 1`).
Validates the gzip magic header so MIPLIB HTML redirects on unarchived solutions (e.g. `*`-marked
entries without solution files) raise a clear `ArgumentError`.
"""
function fetch_miplib_sol(name::AbstractString; sol_index::Int = 1, force::Bool = false)
  stem = _normalize_instance_stem(name)
  if sol_index == 1 && haskey(ENV, "MIPLIB_DIR") && !isempty(ENV["MIPLIB_DIR"])
    mirror = ENV["MIPLIB_DIR"]
    for cand in (joinpath(mirror, "$stem.sol.gz"), joinpath(mirror, "$stem.sol"))
      isfile(cand) && return cand
    end
  end

  fname = sol_index == 1 ? "$stem.sol.gz" : "$(stem)_sol$(sol_index).sol.gz"
  dest = joinpath(miplib_cache_dir(), fname)
  if force || !isfile(dest) || filesize(dest) == 0
    url = "$MIPLIB_SOLUTION_URL_BASE/$stem/$sol_index/$stem.sol.gz"
    tmp = dest * ".part"
    Downloads.download(url, tmp)
    _verify_gzip_header(tmp, url)
    mv(tmp, dest; force = true)
  end
  return dest
end
