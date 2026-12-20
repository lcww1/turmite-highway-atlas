import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRLLLLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨200,268,10,10⟩,0xff3feffbffffffefe3f07c060,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left,.right,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 135241513
def period : Nat := 248

def a0 : Packed := ⟨(201,272),.east,0x101010101010100000001040303050505030000010306040609080700000103040606080b00000001050605090000000000010509070000000000000104060c0000000000000002040000000000⟩
def a64 : Packed := ⟨(205,270),.west,0x20202020101010000000206040407060604000002040605090c0a08000002040507080a0c000000010709070a000000000001070d0a00000000000001070a0d0000000000000004060000000000⟩
def a128 : Packed := ⟨(207,270),.east,0x1010101010100000000010403030503010100000103060406090606040001030407070a0c0a0800010506080a080a0c000001030b0f0a0a00000000000109110c00000000000001070a0d0000000000000004060000000000⟩
def a192 : Packed := ⟨(209,270),.east,0x20202040402000000000206040609050201000002040606080a0706040004060509080a0c0a0800040907080a080a0c000003060c0f0a0a0000000002040a110c00000000000102070a0d0000000000000004060000000000⟩
def a248 : Packed := ⟨(203,274),.east,0x101010101010101000001040303050505030100010306040609080703000103040606080b0b08040105060509080b0e0b0801050907080a090b0c000104060c0f0a0a0000000102040a110c00000000000102070a0d0000000000000004060000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a248 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a248 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a248 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLRLLLLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLLRRRL.blank_if_entry
