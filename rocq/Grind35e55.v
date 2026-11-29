Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 59). *)
Lemma NUM67X316 : 89375041 = 89375043 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
