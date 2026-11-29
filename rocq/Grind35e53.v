Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 57). *)
Lemma NUM67X309 : 89375045 = S 89375044.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
