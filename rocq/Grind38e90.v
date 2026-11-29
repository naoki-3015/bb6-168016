Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 90). *)
Lemma NUM70X210 : 41981434 = 41981435 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
