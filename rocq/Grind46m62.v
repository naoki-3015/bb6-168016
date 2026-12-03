Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s26468 : 2002267315 <= 2282774751.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
