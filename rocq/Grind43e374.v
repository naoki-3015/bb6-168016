Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 435). *)
Lemma NUM75X345 : 87470963 = 2 * 43735480 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
