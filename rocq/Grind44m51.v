Require Import Arith Lia.
Require Import Grind44h.
Lemma P76u8180 : 1 <= 45301647.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
