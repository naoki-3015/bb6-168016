Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 25). *)
Lemma NUM77X19 : 215795944654 = 215795944656 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
