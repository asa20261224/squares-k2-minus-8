import SqCheck.Tables
/-! The certificate for `K = 24`. -/
namespace SqCover
def cert24 : String := include_str ".." / "certificates" / "cover_k24.txt"
def T24 : Tab := ofFinite cert24
end SqCover
