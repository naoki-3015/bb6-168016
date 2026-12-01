Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 276). *)
Lemma NUM75X375 : 312397062 = S 312397061.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
