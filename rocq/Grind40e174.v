Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 255). *)
Lemma NUM72X876 : 46102010 = 46102011 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
