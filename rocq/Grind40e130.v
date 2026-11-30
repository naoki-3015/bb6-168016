Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 215). *)
Lemma NUM72X993 : 92204024 = S 92204023.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
