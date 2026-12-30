import Melpomene.ProfileTiming
import Melpomene.ProfileCore
import Melpomene.ProfileImport
import Melpomene.ProfileLive

/-!
# Profile Facade Barrel

Re-exports the split profiling modules (`ProfileTiming`, `ProfileCore`, `ProfileImport`,
`ProfileLive`) so existing callers importing `Melpomene.Profile` remain unchanged while
proof modules can depend directly on `ProfileCore` and `ProfileTiming`.
-/
