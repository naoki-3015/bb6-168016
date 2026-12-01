Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 372). *)
Lemma NUM75X1327 : 137848006 = S 137848005.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
