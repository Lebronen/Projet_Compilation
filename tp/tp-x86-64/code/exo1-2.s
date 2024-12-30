	.file	"exo1-2.c"
	.text
	.p2align 4
	.globl	fact
	.type	fact, @function
fact:
	endbr64
	movl	$1, %eax
	testl	%edi, %edi
	je	.L1
	.p2align 4,,10
	.p2align 3
.L2:
	imull	%edi, %eax
	subl	$1, %edi
	jne	.L2
.L1:
	ret
	.size	fact, .-fact
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC0:
	.string	"The factorial of %d is %d.\n"
	.section	.text.startup,"ax",@progbits
	.p2align 4
	.globl	main
	.type	main, @function
main:
	endbr64
	pushq	%rax
	popq	%rax
	movl	$10, %edx
	subq	$8, %rsp
	movq	8(%rsi), %rdi
	xorl	%esi, %esi
	call	strtol
	movl	$1, %r8d
	movq	%rax, %rdx
	movl	%eax, %ecx
	testl	%eax, %eax
	je	.L12
	.p2align 4,,10
	.p2align 3
.L11:
	imull	%ecx, %r8d
	subl	$1, %ecx
	jne	.L11
.L12:
	movl	$1, %edi
	movl	%r8d, %ecx
	movl	$.LC0, %esi
	xorl	%eax, %eax
	call	__printf_chk
	xorl	%edi, %edi
	call	exit
	.size	main, .-main
	.ident	"GCC: (Ubuntu 9.4.0-1ubuntu1~20.04.2) 9.4.0"
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a"
	.align 8
	.long	 1f - 0f
	.long	 4f - 1f
	.long	 5
0:
	.string	 "GNU"
1:
	.align 8
	.long	 0xc0000002
	.long	 3f - 2f
2:
	.long	 0x3
3:
	.align 8
4:
