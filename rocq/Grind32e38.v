Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 43). *)
Lemma NUM64X64 : 63215888 = 63215890 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
