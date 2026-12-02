Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 186). *)
Lemma NUM76X27 : 363295462 = 2 * 181647729 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
