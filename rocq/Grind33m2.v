Require Import Arith Lia.
Require Import Grind33h.
Lemma P65s11 : 369934742 <= 373205294.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
