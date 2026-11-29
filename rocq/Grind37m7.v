Require Import Arith Lia.
Require Import Grind37h.
Lemma P69s5239 : 1499907993 <= 1774085757.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
