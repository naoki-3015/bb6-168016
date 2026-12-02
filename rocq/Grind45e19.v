Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 26). *)
Lemma NUM77X20 : 215795944652 = 215795944654 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
