Require Import Arith Lia.
Require Import Grind34h.
Lemma P66u2532 : 1 <= 841704643.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
