Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 448). *)
Lemma NUM75X2220 : 81177042 = 81177044 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
