Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 137). *)
Lemma NUM72X378 : 550461480 = S 550461479.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
