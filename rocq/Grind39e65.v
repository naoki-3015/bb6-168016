Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 68). *)
Lemma NUM71X139 : 79000133 = 2 * 39500065 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
