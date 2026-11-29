Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 47). *)
Lemma NUM68X147 : 192293199 = 192293201 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
