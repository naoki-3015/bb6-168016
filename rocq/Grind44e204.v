Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 282). *)
Lemma NUM76X411 : 119359518 = S 119359517.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
