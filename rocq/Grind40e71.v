Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 162). *)
Lemma NUM72X383 : 273761855 = 2 * 136880926 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
