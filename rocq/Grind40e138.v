Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 222). *)
Lemma NUM72X774 : 77533388 = 2 * 20339238 + 36854912.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
