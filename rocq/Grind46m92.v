Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s33707 : 321473544 + 2 <= 725067516.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
