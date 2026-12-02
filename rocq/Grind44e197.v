Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 276). *)
Lemma NUM76X547 : 124672740 = 124672742 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
