Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 115). *)
Lemma NUM76X346 : 3782172540 = S 3782172539.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
