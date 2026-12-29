namespace Melpomene

/-- Build version string embedded at compile time from the repository `VERSION` file. -/
def buildVersion : String :=
  (include_str ".." / "VERSION").trimAscii.toString

end Melpomene
