import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLRLRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨249,287,8,12⟩,0xfcfefefcfffffcfcfefe7c3c,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 197848886
def period : Nat := 392

def a0 : Packed := ⟨(251,287),.north,0x101010101000000010504040000000002060f0f080500000208030b030900000107010a0000000001050e05000000000105080f080000000102040b030000000001040b000000000001050a0000⟩
def a64 : Packed := ⟨(253,291),.north,0x1010101010000000107070500000000030a131109050000040c060d04090000040c050c00000000030911060000000001070a0f080000000103050b030000000002050b000000000001060b0000⟩
def a128 : Packed := ⟨(253,295),.north,0x1010101010000010207070500000001050b131109050001050c060d04090001050c050c00000001040a120600000001040a0f140900000105080b10040000010205070b000000000102060b0000⟩
def a192 : Packed := ⟨(255,297),.north,0x10403030301000002060f0e070000000208131a12090500010710090e04090001050d060c00000001040a120600000001040a0f140900000105080b10040000010205070b000000000102060b0000⟩
def a256 : Packed := ⟨(255,295),.north,0x10101010101000001070705050200000209131109000000030b161d150b0600030b120a10060a0003070d060c00000001040a120600000001040a0f140900000105080b10040000010205070b000000000102060b0000⟩
def a320 : Packed := ⟨(255,295),.north,0x303030301010002050d0d0705020002060f181209000001060d171e150b0601050c120a10060a0105080d060c00000102040a120600000001040a0f140900000105080b10040000010205070b000000000102060b0000⟩
def a384 : Packed := ⟨(251,287),.south,0x101010101010000010504040502010002060f0f080502000208131b130900000107111a1f160b0601050e150c11060a0105080f080c00000102040b130600000001040b101409000001050a0d10040000010206090c000000000102060b0000⟩
def a392 : Packed := ⟨(253,289),.north,0x101010101010000010504040502010002060f0f080502000208131b130900000107111a1f160b0601050e150c11060a0105080f080c00000102040b130600000001040b101409000001050a0d100400000102070b0d000000000102080d0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a392 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a392 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a392 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLRLRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRLRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRLRLLLRL.blank_if_entry
