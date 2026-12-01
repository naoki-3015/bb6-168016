Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 481). *)
Lemma NUM75X2200 : 63110952 = 2 * 31555475 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
