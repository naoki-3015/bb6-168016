Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 246). *)
Lemma NUM72X686 : 53354089 = 53354091 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
