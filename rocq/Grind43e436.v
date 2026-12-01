Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 491). *)
Lemma NUM75X671 : 56212490 = S 56212489.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
