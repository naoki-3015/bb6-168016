Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 222). *)
Lemma NUM75X64 : 683346289 = 2 * 297937660 + 87470969.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
