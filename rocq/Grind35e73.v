Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 75). *)
Lemma NUM67X485 : 52511810 = S 52511809.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
