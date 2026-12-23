import SqCheck.Data25
namespace SqCover
set_option maxHeartbeats 0 in
theorem row25_10 : checkRow T25 noSkip 200 10 = true := by native_decide
end SqCover
