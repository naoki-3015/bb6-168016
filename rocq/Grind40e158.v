Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 240). *)
Lemma NUM72X999 : 59395068 = 59395070 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
