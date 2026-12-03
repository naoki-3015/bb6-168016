Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 986). *)
Lemma NUM78X2177 : 65244870 = 2 * 32622434 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
