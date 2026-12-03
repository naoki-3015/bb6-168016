Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 983). *)
Lemma NUM78X2179 : 65244874 = S 65244873.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
