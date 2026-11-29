Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 73). *)
Lemma NUM67X481 : 52511810 = 52511811 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
