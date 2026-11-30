Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 209). *)
Lemma NUM72X709 : 97572066 = S 97572065.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
