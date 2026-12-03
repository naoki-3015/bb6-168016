Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 709). *)
Lemma NUM78X3699 : 262069799 = S 262069798.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
