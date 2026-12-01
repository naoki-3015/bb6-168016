Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 251). *)
Lemma NUM75X1579 : 399672013 = S 399672012.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
