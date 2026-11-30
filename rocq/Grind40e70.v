Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 161). *)
Lemma NUM72X382 : 273761855 = 273761857 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
