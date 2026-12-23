import SqCheck.Tables
/-! The certificate for `K = 25`. -/
namespace SqCover
def cert25 : String := include_str ".." / "certificates" / "cover_k25.txt"
def T25 : Tab := ofFinite cert25
end SqCover
