Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 395). *)
Lemma NUM75X915 : 122250653 = 2 * 11610542 + 99029569.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
