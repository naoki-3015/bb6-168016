Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 204). *)
Lemma NUM72X373 : 107965020 = S 107965019.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
