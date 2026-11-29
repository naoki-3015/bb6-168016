Require Import Arith Lia.
Require Import Grind34h.
Lemma P66s2527 : 101835151 + 2 <= 102961226.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
