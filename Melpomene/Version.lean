module

namespace Melpomene

/-- Build version string embedded at compile time from the repository `VERSION` file. -/
public def buildVersion : String :=
  (include_str ".." / "VERSION").trimAscii.copy

end Melpomene
