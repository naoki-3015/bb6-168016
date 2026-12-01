Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s17347 : 70731999 <= 81177047.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
