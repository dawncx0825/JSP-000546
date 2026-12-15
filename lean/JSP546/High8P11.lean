import JSP546.HighCore
namespace JSP546.High
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check8P11 : check 8 11 = true := by decide +kernel
#print axioms check8P11
end JSP546.High
