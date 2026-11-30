Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 79). *)
Lemma NUM71X16 : 42618607 = 2 * 20005393 + 2607821.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
