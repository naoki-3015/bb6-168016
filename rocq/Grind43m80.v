Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s2903 : 44543024 + 1 <= 45267581.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
