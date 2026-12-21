import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLLRRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨541,935,11,11⟩,0x7fcff9ff7ffffc3f87f1fe3fc3f80f,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 2932871970
def period : Nat := 304

def a0 : Packed := ⟨(551,941),.north,0x3030000000000000705050703000000000001060d0d05000000000000000000000500000000000000000000060100000000000000000905020103030000000000070604040703000000000000070707060300000000000000000007040000⟩
def a64 : Packed := ⟨(543,935),.south,0x303000000000000090808090300000000000208101008020000000000000000000702000000000000000000080301010303000000000906060404070300000000070606060704010000000000070707060401000000000000000007040000⟩
def a128 : Packed := ⟨(547,943),.north,0x3030303000000000000000307070300000000000908090c050000000000020810110c050000000000000000000a06010000000000000000090502010303000000000a07060404070300000000080707070704010000000000080808070401000000000000000008050000⟩
def a192 : Packed := ⟨(543,937),.north,0x3030303000000000000000309090300000000000908090d080200000000020810110c070200000000000000000a08030101030300000000090606040407030000000a07060606070603000000080707070705050300000000080808070603000000000000000008050000⟩
def a256 : Packed := ⟨(547,943),.north,0x304040300000000000001050a0a04000000000009090b0e0a0400000000020810110c090501000000000000000a090502010303000000000a0706040407030000000a08070707070603000000080708080807070400000000080808080909040000000000000009070403⟩
def a304 : Packed := ⟨(549,943),.north,0x303000003030000000000030705050703000000000001060d0d050000000000090a0c100d0500000000020810120d0a0601000000000000000a090502010303000000000a0706040407030000000a08070707070603000000080708080807070400000000080808080909040000000000000009070403⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a304 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a304 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a304 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLLRRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLRRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLRRLRLR.blank_if_entry
