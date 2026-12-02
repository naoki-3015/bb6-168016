Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 114). *)
Lemma NUM76X344 : 3782172540 = 2 * 1891086268 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
