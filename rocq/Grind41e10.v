Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 18). *)
Lemma NUM73X8 : 22294047519 = 22294047518 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
