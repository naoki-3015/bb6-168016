Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 154). *)
Lemma NUM76X33 : 815098298 = 2 * 363295462 + 88507374.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
